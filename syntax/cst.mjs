import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { bindOverloads, publicOverloads } from "./overload-bindings.mjs";
import { scanBlocks } from "./block-strings.mjs";
import { sourceView } from "./source-tree.mjs";
import { checkHeaders } from "./headers.mjs";
import { exampleBindings, publicDocumentation } from "./documentation.mjs";

const ohm = await import("ohm-js").catch((error) => {
  process.stderr.write(`ohm-js not found; run npm ci --prefix syntax (${error.message})\n`);
  process.exit(2);
});

const HERE = dirname(fileURLToPath(import.meta.url));
const SKIP = new Set(["space", "comment"]);
const LEXICAL = new Set([
  "ident",
  "underscore",
  "explicitHole",
  "naturalLiteral",
  "numberLiteral",
  "stringLiteral",
  "blockString",
  "moduleDocHead",
  "docHead",
  "attributeHead",
  "attributeText",
  "prefixOp",
  "infixOp",
  "operatorLiteral",
  "levelOpen",
  "runtimeArrow",
  "Variance",
]);
const GROUPING = new Set([
  "Atom_group",
  "Pattern_group",
  "MatchGroup",
  "LevelAtom_group",
  "PurityAtom_group",
  "PurityJoinExpr_group",
  "DimExpr_group",
  "FaceAtom_group",
]);
const LISTS = new Set([
  "NonemptyListOf",
  "nonemptyListOf",
  "ListOf",
  "listOf",
  "TrailingList",
  "NonemptyTrailingList",
]);
const KEEP = new Set([
  "Module",
  "ScopeBody",
  "BlockExpr",
  "ExprStmt",
  "LetDecl",
  "StaticDecl",
  "NamedBinding",
  "PatternBinding",
  "TypeBinder",
  "NameBinder",
  "ValueBinder",
  "TypeDecl",
  "ModuleDecl",
  "FnDecl",
  "PurityArrow",
  "Decreases",
  "PropertyDecl",
  "MethodDecl",
  "CaseDecl",
  "AxiomDecl_function",
  "AxiomDecl_value",
  "PrimitiveDecl_function",
  "ExternDecl_function",
  "PrimitiveDecl_value",
  "SourceAxiom",
  "SourcePrimitive",
  "SourceExtern",
  "CasesBlock",
  "InstanceField",
  "TypeHeaderClause",
  "TypeHeaderClause_membership",
  "TypeHeaderClause_relation",
  "WhereSubject",
  "MembershipDecl",
  "MembershipHead",
  "OperatorDecl",
  "OperatorOverload",
  "OverloadDecl",
  "OverloadCandidate",
  "OperatorChain",
  "PrefixOperand",
  "InfixStep",
  "Visibility",
  "FieldInit",
  "Lambda",
  "LambdaParams",
  "ImplicitLambdaParams",
  "LambdaParam",
  "FunctionType",
  "ImplicitFunctionType",
  "TupleType",
  "TupleTypeField",
  "PolymorphicParam",
  "Parameters",
  "DeclaredParam",
  "Erased",
  "TypedParams",
  "Tuple",
  "ListLiteral",
  "PatternTuple",
  "Pattern_binding",
  "Pattern_wildcard",
  "Atom_hole",
  "LevelAtom_hole",
  "IfExpr",
  "GuardStmt",
  "ReturnExpr",
  "TaskExpr",
  "AwaitExpr",
  "AsDecl",
  "RefinesDecl",
  "NamedCondition",
  "ConditionType",
  "DefaultMatchDecl",
  "MatchExpr",
  "MatchArm",
  "MatchGuard",
  "CtorBody",
  "HeaderTargetExpr",
  "Condition_match",
  "Condition_default",
  "Refinement",
  "ResultAnnotation",
  "LevelParams",
  "LevelArgs",
  "DimType",
  "DimLambda",
  "DimBind",
  "DimProjection",
  "Boundary",
  "FaceArm",
  "TypeGenericParams",
  "TypeGenericParam",
  "QuantifierParams",
  "QuantifierParam",
  "GenericParams",
  "GenericParam",
  ...LEXICAL,
]);
const PUNCT = /^[()[\]{},:;]+$/;
const SCOPES = new Set(["Module", "ScopeBody", "BlockExpr"]);
const RELATIONS = new Map([
  ["infix:<:", { precedence: 40n, fixity: "infix" }],
  ...["~=", "~~"].map((op) => [`infix:${op}`, { precedence: 30n, fixity: "infix" }]),
]);

function keepName(name) {
  return (
    KEEP.has(name) ||
    /_(call|generic|levels|dim|boundary|member|record|fields|named|rest|subtyping|membership|relation|upperBound)$/.test(
      name,
    )
  );
}

function parseArgs(argv) {
  const args = {
    batch: false,
    shape: false,
    grammar: join(HERE, "../spec/grammar/spore.ohm"),
    grammarName: "Spore",
    input: null,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--batch") {
      args.batch = true;
      continue;
    }
    if (arg === "--shape") {
      args.shape = true;
      continue;
    }
    if (arg === "-f" || arg === "--grammarFile") {
      args.grammar = argv[i + 1];
      i += 1;
      continue;
    }
    if (arg === "-g" || arg === "--grammarName") {
      args.grammarName = argv[i + 1];
      i += 1;
      continue;
    }
    if (arg.startsWith("-")) {
      throw new Error(`unknown option ${arg}`);
    }
    args.input = arg;
  }
  if (args.batch && (args.input || args.shape))
    throw new Error("--batch reads requests from stdin");
  if (!args.batch && !args.input) {
    throw new Error("usage: cst.mjs <file.sp> [-f grammar.ohm] [-g Spore] [--shape]");
  }
  return args;
}

function flatten(value) {
  if (value == null || value === "") {
    return [];
  }
  if (Array.isArray(value)) {
    return value.flatMap(flatten);
  }
  return [value];
}

function isNode(value) {
  return value != null && typeof value === "object" && !Array.isArray(value);
}

function operatorDeclarations(node) {
  if (node.n === "OperatorDecl") return [node];
  if (
    ![
      "ModuleItem",
      "ModuleDeclItem",
      "TypeItem",
      "BlockItem",
      "BlockBody_result",
      "BlockBody_statements",
      "VisibleDecl",
      "TypeMember",
    ].includes(node.n)
  )
    return [];
  return node.c.flatMap(operatorDeclarations);
}

function scopeOperators(node, inherited, bindings) {
  const operators = new Map(inherited);
  const local = new Set();
  for (const declaration of node.c.flatMap(operatorDeclarations)) {
    const [fixity, priority, literal] = declaration.c;
    const spelling = JSON.parse(literal.t);
    const role = fixity === "prefix" ? "prefix" : "infix";
    const key = `${role}:${spelling}`;
    if (RELATIONS.has(`infix:${spelling}`)) throw new Error(`reserved operator ${spelling}`);
    if (local.has(key)) throw new Error(`conflicting operator declarations: ${key}`);
    const precedence = BigInt(priority.t);
    local.add(key);
    bindings?.declarations.add(declaration);
    operators.set(key, { precedence, fixity, declaration });
  }
  return operators;
}

function combineChain(children, operators, bindings) {
  // oxlint-disable-next-line unicorn/consistent-function-scoping -- This traversal is private to chain normalization.
  function tokens(node) {
    return ["PrefixOperand", "InfixStep"].includes(node.n) ? node.c.flatMap(tokens) : [node];
  }
  const sequence = children.flatMap(tokens);
  let index = 0;
  function entry(op) {
    const role = op.n === "prefixOp" ? "prefix" : "infix";
    const key = `${role}:${op.t}`;
    const result = operators.get(key);
    if (!result) throw new Error(`undeclared operator: ${key}`);
    return result;
  }
  // oxlint-disable-next-line unicorn/consistent-function-scoping -- This check belongs to the local precedence algorithm.
  function compatible(a, b) {
    if (
      a &&
      a.precedence === b.precedence &&
      (a.fixity === "infix" || b.fixity === "infix" || a.fixity !== b.fixity)
    ) {
      throw new Error("operators at the same precedence require explicit parentheses");
    }
  }
  const priorities = [];
  for (const op of sequence.filter((token) => token.n === "infixOp")) {
    const infix = entry(op);
    while (priorities.length && priorities.at(-1).precedence > infix.precedence) priorities.pop();
    compatible(priorities.at(-1), infix);
    priorities.push(infix);
  }
  function bind(node, { declaration }) {
    if (bindings && declaration) {
      bindings.declarations.add(declaration);
      bindings.uses.set(node, declaration);
    }
    return node;
  }
  function parseOperand(minimum) {
    let left = sequence[index++];
    if (left.n === "prefixOp") {
      const prefix = entry(left);
      left = bind({ n: "Prefix", c: [left, parseOperand(prefix.precedence + 1n)] }, prefix);
    }
    while (index < sequence.length) {
      const op = sequence[index];
      const infix = entry(op);
      if (infix.precedence < minimum) break;
      index += 1;
      const right = parseOperand(infix.precedence + (infix.fixity === "infixr" ? 0n : 1n));
      left = bind({ n: "Infix", c: [left, op, right] }, infix);
    }
    return left;
  }
  return parseOperand(0n);
}

function combine(node, inherited, bindings) {
  if (node == null || typeof node === "string") return node;
  const operators = SCOPES.has(node.n) ? scopeOperators(node, inherited, bindings) : inherited;
  const kids = flatten(node.c.map((child) => combine(child, operators, bindings)));
  if (node.n === "OperatorChain") return combineChain(kids, operators, bindings);
  // peel owns these fresh nodes. Keep declaration identity even for a forward use.
  node.c = kids;
  return node;
}

// Only the fixed relations are intrinsic. Cache one grammar's outermost
// builtin declarations, never a client's scope or a client's checked facts.
let cachedPrelude;
function builtinOperators(source, grammar, semantics) {
  if (!grammar.rules.OperatorDecl) return { operators: RELATIONS, overloads: new Map() };
  if (cachedPrelude?.source === source && cachedPrelude.name === grammar.name) return cachedPrelude;
  const builtin = readFileSync(join(HERE, "../spec/grammar/prelude.sp"), "utf8");
  const { input, blocks } = scanBlocks(builtin);
  const result = grammar.match(input, "Module");
  if (result.failed()) throw new Error(result.message);
  const tree = combine(peel(semantics(result).project(rawView(builtin, blocks))), RELATIONS);
  const operators = scopeOperators(tree, RELATIONS);
  cachedPrelude = { source, name: grammar.name, operators, overloads: publicOverloads(tree) };
  return cachedPrelude;
}

function peel(node, references) {
  if (typeof node === "string") {
    return PUNCT.test(node) ? null : node;
  }
  if (["colon", "keywordBoundary", "Attribute", "ModuleDoc"].includes(node.n)) return null;
  const kids = flatten((node.c ?? []).map((part) => peel(part, references)));
  if (LISTS.has(node.n)) {
    return kids;
  }
  if (GROUPING.has(node.n) || node.n === "FunctionType" || node.n === "TupleType") {
    return kids[0];
  }
  switch (node.n) {
    case "PureResultAnnotation":
      return { n: "ResultAnnotation", c: kids };
    case "IfExpr":
      return { n: "BinaryMatch", c: kids.slice(1) };
    case "NameReference":
      references?.add(kids[0]);
      return kids.length === 1 ? kids[0] : { n: "StructuralTrailer_levels", c: kids };
    case "MemberSelector":
    case "MemberSelector_named":
      return kids;
    case "DimForm_arrow":
      return { n: "DimType", c: [kids[0], kids[2], ...(kids[3] ? [kids[3]] : [])] };
    case "DimForm_lambda":
      return { n: "DimLambda", c: [kids[0], kids[2]] };
    case "ContainerBody":
      return kids[0] ?? { n: "ScopeBody", c: [] };
    case "Expr":
    case "HeaderExpr":
    case "HeaderTargetExpr":
      return kids[0];
    case "RefinedOperand":
      return { n: "RefinedExpr", c: kids };
    case "RestrictedAwaitExpr":
      return { n: "AwaitExpr", c: kids };
    case "ReturnExpr_unit":
    case "ReturnExpr_value":
      return { n: "ReturnExpr", c: kids };
    case "OpenTupleMatch":
    case "TupleMatch":
    case "Atom_tuple":
    case "Atom_emptyTuple":
      return { n: "Tuple", c: kids };
    case "TupleType_empty":
    case "TupleType_nonempty":
      return { n: "TupleType", c: kids };
    case "Pattern_tuple":
    case "Pattern_emptyTuple":
      return { n: "PatternTuple", c: kids };
    case "ArrowParams":
      return { n: "Parameters", c: kids };
    case "FunctionType_parameterList":
    case "FunctionType_implicitList":
    case "FunctionType_domainExpr": {
      const domain =
        node.n === "FunctionType_domainExpr" ? { n: "Parameters", c: [kids[0]] } : kids[0];
      const purity = ["runtimeArrow", "PurityArrow"].includes(kids[1]?.n) ? [kids[1]] : [];
      return {
        n: node.n === "FunctionType_implicitList" ? "ImplicitFunctionType" : "FunctionType",
        c: [domain, ...purity, kids[2]],
      };
    }
    case "LambdaBind_params":
      return { n: "LambdaParams", c: kids };
    case "LambdaBind_implicit":
      return { n: "ImplicitLambdaParams", c: kids };
    case "LambdaBind_single":
      return { n: "LambdaParams", c: [{ n: "LambdaParam", c: kids }] };
    case "TrailedExpr":
    case "RestrictedTrailedExpr":
      return kids.slice(1).reduce((head, suffix) => {
        if (suffix.n === "StructuralTrailer_member" && suffix.c.at(-1)?.n === "LevelArgs") {
          return {
            n: "StructuralTrailer_levels",
            c: [{ n: suffix.n, c: [head, ...suffix.c.slice(0, -1)] }, suffix.c.at(-1)],
          };
        }
        return {
          n: suffix.n === "CtorBody" ? "RecordExpr" : suffix.n,
          c: [head, ...(suffix.n === "CtorBody" ? [suffix] : suffix.c)],
        };
      }, kids[0]);
  }
  let current = { n: node.n, c: kids };
  if (node.t != null) {
    current.t = node.t;
  }
  while (isNode(current)) {
    const remaining = current.c ?? [];
    if (remaining.length === 1 && !keepName(current.n)) {
      current = remaining[0];
      continue;
    }
    break;
  }
  return current;
}

function rawView(source, normalized) {
  return {
    leaf(ctx) {
      const text =
        normalized?.get(ctx.source.startIdx)?.value ??
        source.slice(ctx.source.startIdx, ctx.source.endIdx);
      return ctx.isTerminal() ? text : { n: ctx.ctorName, t: text };
    },
    branch(ctx, children) {
      return { n: ctx.ctorName, c: children };
    },
  };
}

function buildSemantics(grammar) {
  return grammar.createSemantics().addOperation("project(view)", {
    _nonterminal(...children) {
      const { view } = this.args;
      if (SKIP.has(this.ctorName)) return [];
      if (LEXICAL.has(this.ctorName)) return view.leaf(this);
      view.enter?.();
      const contents = children.flatMap((child) => child.project(view));
      return view.branch(this, contents, LISTS.has(this.ctorName));
    },
    _terminal() {
      return this.sourceString.trim() === "" ? [] : this.args.view.leaf(this);
    },
    _iter(...children) {
      return children.flatMap((child) => child.project(this.args.view));
    },
  });
}

// Includes every module that can change an observation from this parser.
export function parserRevision() {
  const hash = createHash("sha256");
  for (const name of [
    "cst.mjs",
    "overload-bindings.mjs",
    "../spec/grammar/prelude.sp",
    "source-tree.mjs",
    "documentation.mjs",
    "block-strings.mjs",
    "headers.mjs",
    "purity.mjs",
    "task.mjs",
    "control.mjs",
    "inferability.mjs",
    "conditions.mjs",
    "receivers.mjs",
    "records.mjs",
    "interpretations.mjs",
    "package-lock.json",
  ]) {
    hash.update(readFileSync(new URL(name, import.meta.url))).update("\0");
  }
  return hash.digest("hex");
}

// On an arrow failure only, recover the former list-domain parse to locate
// the bad binder. Keep the normal grammar authoritative for every success.
function bracketRecovery(grammar) {
  const recovery = ohm.grammar(
    `Recovery <: Base {
      FunctionType_domainExpr<chain> += ListLiteral (arrow | runtimeArrow | PurityArrow) Expression<chain>
    }`,
    { Base: grammar },
  );
  const wrap = recovery.createSemantics();
  return (input, startRule, offset) => {
    const result = recovery.match(input, startRule);
    if (result.failed()) return;
    const pending = [wrap(result)];
    while (pending.length) {
      const node = pending.pop();
      if (node.ctorName === "FunctionType_domainExpr") {
        const [domain, arrow] = node.children;
        if (domain.ctorName === "ListLiteral" && arrow.source.startIdx === offset) {
          const params = grammar.match(domain.sourceString, "GenericParams");
          if (params.succeeded()) return;
          const position = params.getRightmostFailurePosition();
          const point = domain.source.subInterval(position, 0);
          const start = Buffer.byteLength(input.slice(0, point.startIdx), "utf8");
          const end =
            start + Buffer.byteLength(String.fromCodePoint(input.codePointAt(point.startIdx)));
          return {
            start,
            end,
            message:
              point.getLineAndColumnMessage() +
              "Expected a nonempty implicit parameter list before the arrow",
          };
        }
      }
      pending.push(...node.children);
    }
  };
}

// A single compiled grammar serves any number of independent source documents.
export function createParser(grammarSource, grammarName = "Spore") {
  const grammar = ohm.grammars(grammarSource)[grammarName];
  if (!grammar) throw new Error(`grammar ${grammarName} not found`);
  const semantics = buildSemantics(grammar);
  const prelude = () => builtinOperators(grammarSource, grammar, semantics);
  let recover;
  return {
    engine: `ohm-js@${ohm.version}`,
    grammarSha256: createHash("sha256").update(grammarSource).digest("hex"),
    match(source, startRule = grammar.defaultStartRule) {
      const { input, blocks, diagnostic } = scanBlocks(source);
      if (diagnostic) return { accepted: false, diagnostic };
      const result = grammar.match(input, startRule);
      if (result.failed()) {
        const offset = result.getRightmostFailurePosition();
        if (
          grammar.rules.FunctionType_domainExpr &&
          (input.startsWith("->", offset) ||
            input.startsWith("~>", offset) ||
            input.startsWith("-[", offset))
        ) {
          recover ??= bracketRecovery(grammar);
          const problem = recover(input, startRule, offset);
          if (problem) return { accepted: false, diagnostic: problem };
        }
        const end = Buffer.byteLength(source.slice(0, offset), "utf8");
        return { accepted: false, diagnostic: { message: result.message, start: end, end } };
      }
      const root = semantics(result);
      return {
        accepted: true,
        cst: () => root.project(rawView(source)),
        shape: () => combine(peel(root.project(rawView(source, blocks))), prelude().operators),
        operatorBindings(modules) {
          const bindings = { declarations: new Set(), uses: new Map() };
          const references = new WeakSet();
          const { operators, overloads } = prelude();
          const defaults = structuredClone({ operators, overloads });
          const raw = peel(root.project(rawView(source, blocks)), references);
          const tree = combine(raw, defaults.operators, bindings);
          const names = bindOverloads(tree, references, bindings.declarations, defaults, modules);
          return { tree, ...bindings, ...names };
        },
        sourceTree: (limits) => root.project(sourceView(source, { ...limits, blocks })),
        headers: () => checkHeaders(root.project(sourceView(source, { blocks }))),
        bindings: () => exampleBindings(root.project(sourceView(source, { blocks }))),
        documentation: () =>
          publicDocumentation(
            source,
            root.project(sourceView(source, { attributes: true, blocks })),
          ),
      };
    },
  };
}

function projectResult(parser, source, mode) {
  const match = parser.match(source);
  if (!match.accepted) return { accepted: false, message: match.diagnostic.message, tree: null };
  const tree = mode === "recognize" ? null : match[mode]();
  return { accepted: true, message: "", tree };
}

export function parse(source, grammarSource, grammarName = "Spore", shape = false) {
  return projectResult(createParser(grammarSource, grammarName), source, shape ? "shape" : "cst");
}

function main() {
  const args = parseArgs(process.argv.slice(2));
  const parser = createParser(readFileSync(args.grammar, "utf8"), args.grammarName);
  if (args.batch) {
    const request = JSON.parse(readFileSync(0, "utf8"));
    if (request.version !== 1 || !Array.isArray(request.inputs))
      throw new Error("invalid syntax batch");
    const results = request.inputs.map(({ path, source, mode }) => {
      if (!["recognize", "cst", "shape", "headers", "bindings", "documentation"].includes(mode))
        throw new Error("unknown syntax projection");
      if (typeof path === "string" && source === undefined)
        return projectResult(parser, readFileSync(path, "utf8"), mode);
      if (typeof source === "string" && path === undefined)
        return projectResult(parser, source, mode);
      throw new Error("expected one source or path per syntax request");
    });
    process.stdout.write(JSON.stringify({ version: 1, results }) + "\n");
    return;
  }
  const result = projectResult(
    parser,
    readFileSync(args.input, "utf8"),
    args.shape ? "shape" : "cst",
  );
  if (!result.accepted) {
    process.stderr.write(result.message + "\n");
    process.exitCode = 1;
    return;
  }
  process.stdout.write(JSON.stringify(result.tree, null, 2) + "\n");
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    main();
  } catch (error) {
    process.stderr.write(error.message + "\n");
    process.exitCode = 2;
  }
}

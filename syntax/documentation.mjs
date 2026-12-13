const lineEnd = /\r\n|[\r\n\u2028\u2029]/u;
const blank = /^[ \t]*$/u;
const docLine = /^[ \t]*##(?:[ \t](.*))?$/u;

function blockText(lines) {
  const text = lines.map((line) => docLine.exec(line)[1] ?? "").join("\n");
  return text.trim() ? text : null;
}

function moduleDoc(prefix, hasDeclarations) {
  const lines = prefix.split(lineEnd);
  if (hasDeclarations) lines.pop(); // The last fragment is on the first declaration's line.
  const first = lines.findIndex((line) => !blank.test(line));
  if (first < 0) return null;
  let end = first;
  while (end < lines.length && docLine.test(lines[end])) end++;
  if (end === lines.length ? hasDeclarations : !blank.test(lines[end])) return null;
  return blockText(lines.slice(first, end));
}

function declarationDoc(gap, atFileStart) {
  const lines = gap.split(lineEnd);
  lines.pop(); // Indentation of the declaration.
  if (!atFileStart) lines.shift(); // A comment on the previous token's line is trailing.
  let first = lines.length;
  while (first > 0 && docLine.test(lines[first - 1])) first--;
  return blockText(lines.slice(first));
}

function child(node, kind) {
  return node.children?.find((part) => part.kind === kind);
}

// Follow only declaration-tail nodes. An annotation can itself contain blocks,
// record literals and "=" tokens, none of which delimit the implementation.
function signatureEnd(node) {
  for (const part of node.children) {
    if (
      ["ScopeBody", "BlockExpr", "Initializer", "lambdaArrow"].includes(part.kind) ||
      part.text === ";"
    )
      return part.start;
    if (part.kind === "NamedBinding" || /^(Binding|Fn|Method)Tail_/u.test(part.kind))
      return signatureEnd(part);
  }
  return node.end;
}

// Collect public tokens from the same tree as the display signature. A field
// default and an inferred value can change the contract beyond the displayed head.
function contract(decl, end) {
  const tokens = [];
  const binding = child(decl, "NamedBinding");
  const inferred = binding && child(binding, "BindingTail_inferred");
  const full = decl.kind === "InstanceField" || inferred;
  let definition = decl.kind === "OverloadDecl";
  function visit(node) {
    if (node.kind === "Attribute" || node.kind === "ModuleDoc") return;
    if (node.start >= end && ["BlockExpr", "Initializer"].includes(node.kind)) definition = true;
    if (node.children) node.children.forEach(visit);
    else if ((full || node.end <= end) && node.text !== ";") tokens.push(node);
  }
  visit(decl);
  tokens.sort((a, b) => a.start - b.start);
  return {
    tokens: tokens.map((n) => (n.kind === "blockString" ? JSON.stringify(n.value) : n.text)),
    definition,
  };
}

function identity(decl, signature) {
  if (decl.kind === "ImportDecl") {
    const path = child(decl, "ScopePath");
    const names = path
      ? path.children.map((n) => n.text ?? child(n, "ident").text)
      : [child(decl, "ident").text];
    return { kind: "import", name: names.at(-1), target: names.join(".") };
  }
  const binding = child(decl, "NamedBinding") ?? decl;
  const binder = binding.children.find((n) =>
    ["TypeBinder", "NameBinder", "ValueBinder"].includes(n.kind),
  );
  const keyword = decl.children.find((n) => n.kind.endsWith("Kw") && n.kind !== "primitiveKw");
  const kind = keyword?.kind.slice(0, -2) ?? "membership";
  const name = child(binder ?? binding, "ident")?.text ?? signature;
  const origin =
    decl.kind === "AxiomDecl"
      ? "axiom"
      : decl.kind === "PrimitiveDecl" || child(decl, "primitiveKw")
        ? "primitive"
        : null;
  return { kind, name, ...(origin && { origin }) };
}

function literalValue(literal) {
  return literal.value ?? literal.text.slice(1, -1).replace(/\\(["\\])/gu, "$1");
}

function metadata(item, docstring, errors) {
  const result = { docstring, examples: [] };
  for (const attribute of item.children ?? []) {
    if (attribute.kind !== "Attribute") continue;
    const [head, , literal] = attribute.children;
    const value = literalValue(literal);
    const key = head.text === "@doc" ? "docstring" : head.text.slice(1).replace(/^doc\./u, "");
    const repeated = key === "example" ? result.examples.includes(value) : result[key] != null;
    if (!value.trim() || repeated) {
      errors.push({ start: head.start, message: (repeated ? "duplicate " : "empty ") + head.text });
    } else if (key === "example") result.examples.push(value);
    else {
      result[key] = value;
      if (literal.offsets) result.doc_offsets = literal.offsets;
    }
  }
  return result;
}

// Read only trivia between parsed siblings. A multiline literal can contain
// entire lines starting with ##, and source-tree offsets count UTF-8 bytes.
export function publicDocumentation(source, module) {
  const bytes = Buffer.from(source);
  const slice = (start, end) => bytes.toString("utf8", start, end);
  const declarations = [];
  const errors = [];
  function visit(scope, previousEnd, prefix, ownerVisibility) {
    for (const item of scope.children) {
      const declared = item.kind === "VisibleDecl" ? item.children.at(-1) : item;
      const visibility = child(item, "Visibility");
      const access = declared.kind === "CaseDecl" ? ownerVisibility : visibility;
      const doc = metadata(
        item,
        declarationDoc(slice(previousEnd, item.start), previousEnd === 0),
        errors,
      );
      if (declared.kind === "CasesBlock") {
        if (child(item, "Attribute"))
          errors.push({ start: item.start, message: "attach attributes to individual cases" });
        visit(declared, declared.start, prefix, ownerVisibility);
      } else if (access) {
        const end = signatureEnd(declared);
        const signature = slice((visibility ?? child(declared, "caseKw")).start, end).trimEnd();
        const info = identity(declared, signature);
        const name = prefix + info.name;
        declarations.push({
          ...info,
          ...contract(declared, end),
          name,
          signature,
          visibility: slice(access.start, access.end),
          start: item.start,
          end: item.end,
          ...doc,
        });
        const body = child(declared, "ScopeBody");
        if (body) visit(body, body.start, name + ".", access);
      }
      previousEnd = item.end;
    }
  }
  visit(module, 0, "");
  const prefix = slice(0, module.children[0]?.start ?? bytes.length);
  const explicit = child(module, "ModuleDoc");
  let body = moduleDoc(prefix, module.children.length > 0);
  if (explicit) {
    const text = literalValue(explicit.children[2]);
    if (body || !text.trim())
      errors.push({
        start: explicit.start,
        message: body ? "duplicate @doc.module" : "empty @doc.module",
      });
    else body = text;
  }
  return {
    module: body,
    ...(explicit?.children[2].offsets && { module_offsets: explicit.children[2].offsets }),
    declarations,
    ...(errors.length && { errors }),
  };
}

// A selected expectation refers to a top-level binding in a conformance case.
// Keep this separate from the public index, which must never expose private members.
export function exampleBindings(module) {
  const bindings = [];
  for (const item of module.children) {
    const decl = item.kind === "VisibleDecl" ? item.children.at(-1) : item;
    if (decl.kind === "StaticDecl" || decl.kind === "FnDecl") {
      bindings.push({ name: identity(decl).name, start: item.start, end: item.end });
    }
  }
  return bindings;
}

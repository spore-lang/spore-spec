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

// Read only trivia between parsed siblings. A multiline literal can contain
// entire lines starting with ##, and source-tree offsets count UTF-8 bytes.
export function publicDocumentation(source, module) {
  const bytes = Buffer.from(source);
  const declarations = [];
  function visit(scope, previousEnd) {
    for (const item of scope.children) {
      const declared = item.kind === "VisibleDecl" ? item.children.at(-1) : item;
      const visible = item.children?.[0]?.kind === "Visibility";
      if (declared.kind === "CasesBlock") {
        visit(declared, declared.start);
      } else {
        if (visible) {
          declarations.push({
            start: item.start,
            end: item.end,
            docstring: declarationDoc(
              bytes.toString("utf8", previousEnd, item.start),
              previousEnd === 0,
            ),
          });
        }
        if (visible || declared.kind === "MembershipDecl") {
          const body = declared.children?.find((node) => node.kind === "ScopeBody");
          if (body) visit(body, body.start);
        }
      }
      previousEnd = item.end;
    }
  }
  visit(module, 0);
  const prefix = bytes.toString("utf8", 0, module.children[0]?.start ?? bytes.length);
  return { module: moduleDoc(prefix, module.children.length > 0), declarations };
}

// Ohm has no backreferences. Resolve the matching delimiter before recognition,
// hiding only mismatched line-initial quote runs. Keep every source offset intact.
const newline = /\r\n|[\r\n\u2028\u2029]/gu;
const space = /^[ \t]*/u;

function failure(source, index, message) {
  const start = Buffer.byteLength(source.slice(0, index));
  const line = source.slice(0, index).split(newline).length;
  return { diagnostic: { start, end: start, message: "Line " + line + ": " + message } };
}

export function scanBlocks(source) {
  const blocks = new Map();
  if (!source.includes('"""')) return { input: source, blocks };
  const token = /#[^\r\n\u2028\u2029]*|"{3,}|"(?:\\[\s\S]|[^"\\])*"/gu;
  const lines = /([ \t]*)("*)([^\r\n\u2028\u2029]*)(\r\n|[\r\n\u2028\u2029]|$)/uy;
  const pieces = [];
  let last = 0;
  let byte = 0;
  let previous = 0;
  let opening;
  while ((opening = token.exec(source))) {
    const delimiter = opening[0];
    if (!delimiter.startsWith('"""')) continue;
    const start = opening.index;
    const header = /^[ \t]*(?:\r\n|[\r\n\u2028\u2029])/u.exec(source.slice(token.lastIndex));
    if (!header) return failure(source, start, "expected a newline after the block delimiter");
    lines.lastIndex = token.lastIndex + header[0].length;
    const body = [];
    for (;;) {
      const line = lines.exec(source);
      const [, indent, quotes, rest, end] = line;
      if (quotes === delimiter) {
        const close = line.index + indent.length;
        token.lastIndex = close + quotes.length;
        const values = [];
        const offsets = [];
        for (const { index, text } of body) {
          const blank = text.match(space)[0].length === text.length;
          if (!text.startsWith(indent) && !(blank && indent.startsWith(text)))
            return failure(
              source,
              index,
              "indentation does not match closing delimiter at byte " +
                Buffer.byteLength(source.slice(0, close)),
            );
          const content = index + Math.min(indent.length, text.length);
          byte += Buffer.byteLength(source.slice(previous, content));
          previous = content;
          offsets.push(byte);
          values.push(text.slice(indent.length));
        }
        blocks.set(start, { width: delimiter.length, value: values.join("\n"), offsets });
        break;
      }
      if (!end)
        return failure(source, start, "unclosed block, expected " + delimiter.length + " quotes");
      if (quotes.length >= 3) {
        const from = line.index + indent.length;
        pieces.push(source.slice(last, from), " ".repeat(quotes.length));
        last = from + quotes.length;
      }
      body.push({ index: line.index, text: indent + quotes + rest });
    }
  }
  pieces.push(source.slice(last));
  return { input: pieces.join(""), blocks };
}

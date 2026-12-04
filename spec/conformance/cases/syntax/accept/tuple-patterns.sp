static value = match item { () => (), (let x,) => x, (let x, let y,) => (y, x), (let x) => x };

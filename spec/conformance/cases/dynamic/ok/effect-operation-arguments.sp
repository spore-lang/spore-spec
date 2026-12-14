effect Echo { fn echo[A: Type@<0>](x: A) -> A; }
static answer = handle { Echo.echo[Int](42) } {
    Echo.echo[A](let x) => k => k(x)
};

effect Echo { fn echo[A: Type@<0>](x: A) -> A; }
static answer = handle { perform Echo.echo[Int](42) } with {
    on Echo.echo[A](let x) resume k => k(x)
};

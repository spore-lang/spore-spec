type T {
    pub fn@<u> f[A: Universe@<u>](value: A) -> A
        # A newline or comment does not introduce a different definition form.
        = value;
}

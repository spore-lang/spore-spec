type Count {
    pub field n: Int;
    as super: Int = n;
    from n;
}
static from = 1;
static super = from;

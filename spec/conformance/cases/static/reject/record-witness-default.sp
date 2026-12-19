type Tagged {
    pub field raw: Int;
    pub erased field tag: Int = 99;
    refines raw;
}
static bad: Tagged = 47;

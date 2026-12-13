type Gate {
    pub field tag: Type@<0>;
    pub field value: tag;
    match Gate { value: tag {}, ... };
}

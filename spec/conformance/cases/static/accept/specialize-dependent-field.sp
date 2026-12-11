type Box {
    pub field Element: Type;
    pub field value: Element;
    pub field witness: (value ~= value);
}
type IntBox <: Box {
    pub property Element: Type = Int;
    pub property witness: (self.value ~= self.value) = refl(self.value);
}
static box = IntBox { value: 7 };
static number: Int = box.value;
static view: Box = box;

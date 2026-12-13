module flags {
    pub type Flag {
        field bit: Bool;
        pub property enabled: Bool = self.bit;
        pub fn on() -> Flag { Flag { bit: true } }
        pub fn off() -> Flag { Flag { bit: false } }
    }
}

static hidden = flags.Flag.on().bit;

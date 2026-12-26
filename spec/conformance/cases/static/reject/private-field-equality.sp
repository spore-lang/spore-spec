module flags {
    pub type Flag {
        field bit: Bool;
        pub property enabled: Bool = bit;
        pub open fn on() -> Flag { Flag { bit: true } }
        pub open fn off() -> Flag { Flag { bit: false } }
    }
}

static wrong: Id[flags.Flag, flags.Flag.on(), flags.Flag.off()] = refl(flags.Flag.on());

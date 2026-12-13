module flags {
    pub type Flag {
        field bit: Bool;
        pub property enabled: Bool = self.bit;
        pub fn rebuild(x: Flag) -> Id[Flag, Flag { bit: x.bit }, x] { refl(x) }
        pub fn on() -> Flag { Flag { bit: true } }
        pub fn off() -> Flag { Flag { bit: false } }
    }
}

static observed: (flags.Flag.on().enabled ~= true) = refl(true);
static copied = flags.Flag.rebuild(flags.Flag.off());

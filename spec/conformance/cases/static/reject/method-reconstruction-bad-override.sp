type Maybe {
    cases { pub case None; pub case Some { pub field value: Int; } }

    pub fn rebuild(value: Maybe) -> Maybe {
        match value {
            Maybe.None {} => Maybe.None {},
            Maybe.Some { value: let item } => Maybe.Some { value: item }
        }
    }

    pub method is_some() -> Bool {
        let value: Maybe = self;
        match value { Maybe.None {} => false, Maybe.Some { value: _ } => true }
    }

}

type WrongNone { pub method is_some() -> Bool { true } }
impl WrongNone <: Maybe.None;
static changed: Maybe = WrongNone {};
static invalid: (Maybe.rebuild(changed) == changed) = builtin.path.refl[Maybe, changed].to_eq();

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

fn rebuild_identity(value: Maybe, witness: Maybe.rebuild(value) ~= value) -> (Maybe.rebuild(value) == value) {
    witness.to_eq()
}
static concrete: Maybe = Maybe.Some { value: 1 };
static witness: (Maybe.rebuild(concrete) ~= concrete) = builtin.path.refl;
static verified: (Maybe.rebuild(concrete) == concrete) = rebuild_identity(concrete, witness);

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

    pub method reconstruction() -> ({
        let value: Maybe = self;
        Maybe.rebuild(value) ~= value
    }) {
        let value: Maybe = self;
        match value { Maybe.None {} => builtin.path.refl, Maybe.Some { value: _ } => builtin.path.refl }
    }
}

fn rebuild_identity(value: Maybe) -> (Maybe.rebuild(value) ~= value) { value.reconstruction() }
static concrete: Maybe = Maybe.Some { value: 1 };
static verified: (Maybe.rebuild(concrete) ~= concrete) = concrete.reconstruction();

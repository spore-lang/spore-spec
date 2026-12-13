type Maybe {
    cases { case None; case Some { pub field value: Int; } }

    pub fn rebuild(value: Maybe) -> Maybe {
        match value {
            Maybe.None {} => Maybe.None {},
            Maybe.Some { value: let item } => Maybe.Some { value: item }
        }
    }

    pub method is_some() -> Bool {
        match self {
            Maybe.None {} => false,
            Maybe.Some { value: _ } => true
        }
    }

    pub method reconstruction() -> (Maybe.rebuild(self) ~= self) {
        match self {
            Maybe.None {} => refl(Maybe.None {}),
            Maybe.Some { value: let item } => refl(Maybe.Some { value: item })
        }
    }
}

fn rebuild_identity(value: Maybe) -> (Maybe.rebuild(value) ~= value) { value.reconstruction() }
static concrete: Maybe = Maybe.Some { value: 1 };
static verified: (Maybe.rebuild(concrete) ~= concrete) = concrete.reconstruction();

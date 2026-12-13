type Box[A: Type] {
    cases { case Pack { field value: A; } }
    pub static obj: Type -> Type = X => Box[X];
    pub static map: [X,Y] -> (X -> Y) -> Box[X] -> Box[Y] = [X,Y] => f => value => match value { Box[X].Pack { value: let x } => Box[Y].Pack { value: f(x) } };
    pub static identity = [X] => funext(value => match value { Box[X].Pack { value: let x } => builtin.refl(value) });
    pub static composition = [X,Y,Z] => (f,g) => funext(value => match value { Box[X].Pack { value: let x } => builtin.refl(Box[Z].Pack { value: g(f(x)) }) });
    pub static functor: Functor[types, types] = Functor[types, types] {
        obj: Box.obj, map: Box.map, identity: Box.identity, composition: Box.composition
    };
}

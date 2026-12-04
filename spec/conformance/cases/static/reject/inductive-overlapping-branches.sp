type Existing; type Wrong { cases { case A ; case B ; }
impl A :> Existing;
impl B :> Existing; }

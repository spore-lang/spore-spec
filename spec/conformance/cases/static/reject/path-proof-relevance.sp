import cubical;

axiom static first: (1 ~~ 1);
axiom static second: (1 ~~ 1);
static wrong: (first ~~ second) = cubical.Path.refl(first);

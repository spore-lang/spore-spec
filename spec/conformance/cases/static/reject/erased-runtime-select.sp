fn read(erased first: Bool, left: () ~> Int, right: () ~> Int) ~> Int {
    if first { left() } else { right() }
}

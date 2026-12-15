type Package { field carrier: Type@<0>; }
effect Store { fn put(value: Package) -> Unit; }

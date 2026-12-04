module Empty; type Unit; type Flag { cases { pub case None; } } static unit: Unit = Unit {}; static flag: Flag = Flag.None {};

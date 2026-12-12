type Evidence { field same: [X] -> (X ~= X); field again: [X] -> () -> (X ~= X); } static reflexive: [X] -> (X ~= X) = [X] => { builtin.refl(X) };

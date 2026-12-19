// The arguments of $display are expressions, and are type checked.
module main;
  initial $display("%d", no_such_variable);
endmodule

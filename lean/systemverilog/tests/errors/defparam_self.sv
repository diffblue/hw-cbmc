// the value of a defparam that sets a parameter of its own instance
// cannot depend on that parameter
module m;
  parameter int P = 1;
  defparam P = P + 1;
endmodule

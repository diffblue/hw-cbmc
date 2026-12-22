// An initial value that depends on the value at time 0 of an input, of a
// variable with a continuous driver, or on a condition on such a value, is
// not synthesized (6.20.6: 'ci' is the value of 'i' at time 0).
module err_init(input logic [3:0] a, input logic i, output logic [3:0] m, z, k, output logic c);
  logic [3:0] v;
  always_comb v = a;
  initial m = v;
  initial if (i) z = 1;
  initial begin k = a; k = 4'd2; end
  const logic ci = i;
  assign c = ci;
endmodule

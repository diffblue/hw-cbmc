// A loop whose bound is not a constant cannot be unrolled; delays are
// ignored (warning); real variables are not synthesized.
module err_nonconst(input logic [3:0] n, input logic [7:0] a, output logic [7:0] y, output logic z);
  real r;
  always_comb begin
    y = 0;
    for (int i = 0; i < n; i++) y = y + a;
  end
  assign #3 z = a[0];
endmodule

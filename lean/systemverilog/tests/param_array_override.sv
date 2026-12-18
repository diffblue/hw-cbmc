// Overrides of parameters with unpacked dimensions and assignment
// patterns as parameter values (23.10, 10.9).
module a #(parameter int P[4] = '{1, 2, 3, 4}, parameter logic [7:0] Q[2] = '{1, 2},
           parameter int D[] = '{5});
  localparam int S = P[0] + Q[1] + D[0];
endmodule
module top;
  localparam int C[4] = '{5, 6, 7, 8};
  a #(.P(C), .Q('{300, 4}), .D('{1, 2})) u();
endmodule

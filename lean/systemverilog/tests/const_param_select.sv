// Bit-selects and part-selects of parameters in constant expressions
// (A.8.4: constant_primary ::= ps_parameter_identifier constant_select).
package sel_pkg;
  localparam logic [15:0] Mask = 16'hF0A5;
endpackage
module const_param_select #(parameter [1:0] LINK_MODE = 2'b10, parameter int N = 4) ();
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  localparam W = LINK_MODE[1] ? 8 : 4;
  wire [W-1:0] x;
  `CHECK(c1, $bits(x) == 8)
  localparam logic [7:0] LM = 8'b1011_0110;
  `CHECK(c2, LM[1:0] + 3 == 5 && LM[7:4] == 4'hB)
  localparam logic [31:0] X = 32'hDEAD_BEEF;
  `CHECK(c3, X[$clog2(N) +: 8] == 8'hBB && X[31 -: 4] == 4'hD)
  // a descending range, a packed array, and an ascending range
  localparam logic [0:7] A = 8'b1000_0001;
  `CHECK(c4, A[0] == 1'b1 && A[1] == 1'b0 && A[0:3] == 4'b1000)
  localparam logic [3:0][7:0] PA = 32'h11_22_33_44;
  `CHECK(c5, PA[0] == 8'h44 && PA[3] == 8'h11 && PA[2][3:0] == 4'h2 && PA[1:0] == 16'h3344)
  // an element of an unpacked array parameter
  localparam int UA [4] = '{10, 20, 30, 40};
  localparam int UB [1:3] = '{1, 2, 3};
  `CHECK(c6, UA[2] == 30 && UB[3] == 3)
  // a select of a package parameter
  `CHECK(c7, sel_pkg::Mask[3:0] == 4'h5 && sel_pkg::Mask[15] == 1'b1)
  // a select out of range is x (11.5.1)
  `CHECK(c8, $isunknown(LM[8]) && LM[-1] === 1'bx)
  // the select of a replication count and of a generate condition
  if (LINK_MODE[0]) begin : g_no
    logic n;
  end else begin : g_yes
    logic [$bits({LM[2:1]{2'b11}})-1:0] y;
  end
  `CHECK(c9, $bits(g_yes.y) == 6)
endmodule

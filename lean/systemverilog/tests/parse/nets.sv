// --show-parse of net types (6.6, 6.7), nettypes (6.6.7), strengths
// (6.3.2), gates (28), instances with parameter and port connections
// (23.3.2, 23.3.3), structures and unions (7.2, 7.3), case items (12.5)
// and generate case (27.5); checked by tests/run.sh against nets.expected
package P;
  nettype real rnet;
  function automatic real rsum(input real d[]);
    rsum = 0.0;
    foreach (d[i]) rsum += d[i];
  endfunction
endpackage

nettype real rsumnet with P::rsum;    // 6.6.7 with a resolution function

module child #(parameter int W = 1, parameter type T = logic)
  (input wire [W-1:0] a, output T y, inout wire z);
  assign y = T'(a);
endmodule

module nets;
  // 6.6: every built-in net type
  wire w0; tri w1; wand w2; triand w3; wor w4; trior w5;
  tri0 w6; tri1 w7; supply0 w8; supply1 w9; uwire w10; trireg w11;
  trireg (small) w12;                 // 6.6.4.2 charge strength
  wire (strong0, weak1) #(1, 2) w13 = 1'b0;  // 6.3.2, 6.6.2
  wire signed [3:0] #3 w14;
  interconnect ic;                    // 6.6.8
  P::rnet rn;                         // 6.6.7 user-defined nettypes
  rsumnet rs;
  // 7.2, 7.3: structure and union members, packed and unpacked
  typedef struct packed signed { bit [3:0] hi; logic lo; } ps_t;
  typedef union packed { ps_t s; bit [4:0] b; } pu_t;
  typedef struct { int i; byte arr [2]; } us_t;
  typedef union tagged { void none; int some; } tu_t;
  ps_t ps; pu_t pu; us_t us; tu_t tu;
  logic [3:0] a4, y4;
  wire [3:0] y1, y2, wa;
  logic [1:0][3:0] p2;               // two packed dimensions
  // 28.3: gates with names, ranges, strengths and delays
  and g1 (w0, w1, w2), (w3, w4, w5);
  nand (weak0, pull1) #2 g2 [1:0] (wa[1:0], a4[1:0], a4[3:2]);
  bufif1 #(1, 2, 3) (w4, w1, w2);
  // 23.3.2 parameter connections: ordered, named, types, empty
  child #(4, logic [3:0]) c1 (a4, y1, w4);
  child #(.W(4), .T(logic [3:0])) c2 (.a(a4), .y(y2), .z());
  child #(.W()) c3 (.a(w0), .y(), .z);    // named, empty, .name
  child #(4) c4 [1:0] (.*);              // instance array, .*
  logic [3:0] a;
  wire [1:0] y;
  wire z;
  int sel;
  // 12.5 case items: several labels, default
  always_comb
    unique case (sel)
      0, 1: y4 = 4'd1;
      2: y4 = 4'd2;
      default: y4 = 4'd0;
    endcase
  // 27.5 generate case
  case (2)
    1: begin : one wire g; end
    2, 3: begin : two wire g; end
    default: begin : other wire g; end
  endcase
  // 6.24.1 casts to simple types
  initial sel = int'(a4) + shortint'(byte'(a4)) + integer'(1.5) + longint'(real'(sel));
endmodule

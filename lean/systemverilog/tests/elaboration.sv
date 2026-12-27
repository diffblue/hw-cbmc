// Elaboration of the design from its top-level modules (23.3.1, 23.10,
// 27.3, 27.5): only the selected generate blocks are elaborated, with the
// parameter values of each instance.

// Generate blocks that are not selected are not elaborated: missing
// modules or primitives, zero replications and loops without iterations
// (27.5, 27.4).
module targets #(parameter TARGET = "GENERIC", parameter int W = 1)
  (input logic i, output logic o, output logic [3:0] b, output logic [3:0] c);
  if (TARGET == "XILINX") begin : g_xilinx
    BUFG bufg_inst (.I(i), .O(o));
  end else begin : g_generic
    assign o = i;
  end
  if (W > 1) begin : g_wide
    assign b = {(W-1){1'b0}};
  end else begin : g_narrow
    assign b = 4'b0;
  end
  case (TARGET)
    "ASIC": begin : g_asic
      SRAM_MACRO_64x32 ram ();
    end
    default: begin : g_default
      assign c = {{(4-W){1'b0}}, {W{i}}};
    end
  endcase
  for (genvar k = 0; k < W - 1; k++) begin : g_none
    missing_cell u ();
  end
endmodule

// Two generate constructs with complementary conditions: only one is
// elaborated, so 'v' has a single kind of driver (6.5).
module drivers #(parameter bit SECURE = 0) (input logic d, output logic q);
  logic v;
  if (SECURE == 0) begin : g_off
    always_comb v = 1'b0;
  end
  if (SECURE == 1) begin : g_on
    assign v = d;
  end
  assign q = v;
endmodule

// A parameter without a default: the module is only elaborated for its
// instances (6.20.2), here with W = 4 and W = 8; the zero replication is
// legal inside the concatenation (11.4.12.1).
module sub #(parameter int W, parameter int K = 1)
  (input logic [W-1:0] a, output logic [7:0] y);
  assign y = {{(8-W){1'b0}}, a};
  if (W == 8) begin : g_full
    wire [W-1:0] full = a;
  end else begin : g_part
    wire [W-1:0] part = a;
  end
endmodule

// A module that is only instantiated in a block that is not selected is
// not part of the design.
module only_unselected #(parameter int N) ();
  logic [N-1:0] x;
endmodule

module top (input logic [7:0] x, output logic [7:0] y4, output logic [7:0] y8);
  sub #(.W(4)) u4 (.a(x[3:0]), .y(y4));
  sub #(.W(8), .K(4)) u8 (.a(x), .y(y8));
  // hierarchical references into the selected blocks of each instance
  wire [3:0] p = u4.g_part.part;
  wire [7:0] f = u8.g_full.full;
  if (0) begin : g_never
    only_unselected #(.N(0)) n ();
  end
  // the iterations of a loop with the genvar in the parameter values
  for (genvar i = 1; i <= 3; i++) begin : g_loop
    leaf #(.N(i)) l ();
  end
endmodule

module leaf #(parameter int N = 0) ();
  // N = 0 only for the defaults, which are never elaborated here
  if (N == 0) begin : g_zero
    no_such_module m ();
  end
  logic [N-1:0] v = {N{1'b1}};
endmodule

// Zero replications inside concatenations (11.4.12.1), also nested and
// in constant expressions: {2'b10, {0{1'b1}}, 2'b01} == 4'b1001.
module repl #(parameter int P = 32) (input logic [31:0] a, output logic [31:0] b);
  localparam logic [3:0] C = {2'b10, {0{1'b1}}, 2'b01};
  logic [C:0] w;          // 10 bits
  // each array has size 1 if the value is right, an illegal size otherwise
  localparam logic [3:0] D = {{0{1'b1}}, 4'h5};
  localparam logic [7:0] E = {{(P-32){2'b11}}, 4'h5, {0{1'b0}}, 4'ha};
  bit chk_c [(C == 4'b1001) ? 1 : -1];
  bit chk_d [(D == 4'h5) ? 1 : -1];
  bit chk_e [(E == 8'h5a) ? 1 : -1];
  bit chk_w [($bits({{0{1'b1}}, 4'h5}) == 4) ? 1 : -1];
  assign b = {{32-P{1'b1}}, a[P-1:0]};
  wire [3:0] n = {2{{0{a}}, a[1:0]}};
  wire [1:0] m = {{0{1'b1}}, {{0{a}}, a[0]}, 1'b0};
endmodule

// Not instantiated, but with a parameter without a default: not
// implicitly instantiated, so not a top-level module (6.20.2).
module unused_nodefault #(parameter int P) ();
  logic [P-1:0] x = {P{1'b0}};
endmodule

// Only instantiated in a block that is not selected: not part of the
// design, so not elaborated (27.5), like the block itself.
module only_in_unselected;
  missing_macro m ();
  wire w = undeclared_name;
endmodule
module top2;
  if (0) begin : g
    only_in_unselected o ();
  end
endmodule

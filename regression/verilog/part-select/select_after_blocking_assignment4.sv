module main(input clk, input [7:0] a, b, input [2:0] i, input c);

  // Selects with a variable index of a value that depends on the path, that
  // went through vectors with other ranges, or that is a part of the value
  // of a packed struct.  The index is an index into the declared range of
  // what is selected from (1800-2017 7.4.5, 11.5.1).
  logic [11:4] v_if, v_case, v_chain;
  logic [0:7] w_chain;
  bit signed [3:-4] x_chain;
  struct packed { bit [11:4] f; bit [0:3] g; } s;
  integer k;
  logic signed [0:31] ascending;
  logic r_if, r_case, r_v, r_w, r_x, r_k;
  logic [3:0] r_f;

  always_comb begin
    if(c) v_if = a; else v_if = b;
    r_if = v_if[i + 4];
  end

  always_comb begin
    v_case = 'h35;
    case(i[1:0])
      0: v_case = a;
      1: v_case = b;
    endcase
    r_case = v_case[i + 4];
  end

  always_comb begin
    x_chain = b;
    w_chain = x_chain;
    v_chain = w_chain;
    r_x = x_chain[$signed({1'b0, i}) - 4];
    r_w = w_chain[i];
    r_v = v_chain[i + 4];
  end

  // the member f is the concatenation
  always_comb begin
    s = {4'b0, b[3:0], 4'b0};
    r_f = s.f[i[1:0] + 4 +: 4];
  end

  // an integer has the range [31:0]
  assign ascending = {a, b, a, b};

  always_comb begin
    k = ascending;
    r_k = k[i];
  end

  wire [7:0] expected_if = c ? a : b;
  wire [7:0] expected_case = i[1:0] == 0 ? a : i[1:0] == 1 ? b : 'h35;
  wire [7:0] expected_f = b[3:0];

  p0: assert property (@(posedge clk) r_if == expected_if[i]);
  p1: assert property (@(posedge clk) r_case == expected_case[i]);
  p2: assert property (@(posedge clk) r_v == b[i]);
  p3: assert property (@(posedge clk) r_w == b[7 - i]);
  p4: assert property (@(posedge clk) r_x == b[i]);
  p5: assert property (@(posedge clk) r_f == expected_f[i[1:0] +: 4]);
  p6: assert property (@(posedge clk) r_k == b[i]);
  p7: assert property (@(posedge clk) r_w == b[i]);
  p8: assert property (@(posedge clk) r_v == b[7 - i]);

endmodule

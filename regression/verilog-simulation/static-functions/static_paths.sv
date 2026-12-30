// The design of regression/verilog-rtl/static-functions/static_paths.sv,
// with a testbench that prints what static_paths.stim prints there.
// Static variables that a call writes on some paths only keep their
// values on the others (13.3.2, 13.4.2).
// Expected: edge 1: c = 1, s = 0, a = 3: both write: y1 = 3, y2 = 3;
// edge 2: c = 0, s = 2, a = 5: neither writes: y1 = y2 = 3;
// edge 3: c = 1, s = 1, a = 6: y1 = 6, y2 = 6 + 1 = 7;
// edge 4: c = 0, s = 3, a = 9: neither writes: y1 = 6, y2 = 7.
module static_paths(input logic clk, input bit c, input bit [1:0] s, input bit [3:0] a,
                    output bit [3:0] y1, y2);
  function bit [3:0] f1(input bit c, input bit [3:0] v);
    static bit [3:0] k;
    if (c) k = v;
    return k;
  endfunction
  function bit [3:0] f2(input bit [1:0] s, input bit [3:0] v);
    case (s)
      2'd0: f2 = v;
      2'd1: f2 = v + 4'd1;
    endcase
  endfunction
  always_ff @(posedge clk) begin
    y1 <= f1(c, a);
    y2 <= f2(s, a);
  end
endmodule

module static_paths_tb;
  logic clk;
  bit c;
  bit [1:0] s;
  bit [3:0] a, y1, y2;
  static_paths dut(.clk, .c, .s, .a, .y1, .y2);
  task edge_(input bit c_, input bit [1:0] s_, input bit [3:0] a_);
    clk = 0;
    c = c_;
    s = s_;
    a = a_;
    #1 clk = 1;
    #1 $display("a=%b y1=%b y2=%b", a, y1, y2);
  endtask
  initial begin
    edge_(1'b1, 2'd0, 4'd3);
    edge_(1'b0, 2'd2, 4'd5);
    edge_(1'b1, 2'd1, 4'd6);
    edge_(1'b0, 2'd3, 4'd9);
  end
endmodule

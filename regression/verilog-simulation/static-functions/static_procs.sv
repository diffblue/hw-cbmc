// The design of regression/verilog-rtl/static-functions/static_procs.sv,
// with a testbench that prints what static_procs.stim prints there.
// Static functions whose static variables every call writes before it
// reads them, called from a continuous assignment and from several
// procedures.
// Expected: a = 4, b = 3: y1 = a + 1 = 5; y3 counts up to the first 1 bit
// of a (bit 2): 2; y4 = sat(7) = 7; after the edge y2 = b + 1 = 4.
// a = b = 15: y1 = 0; y3 = 0 (bit 0 is 1); y4 = sat(14) = 12; y2 = 0.
module static_procs(input logic clk, input bit [3:0] a, b, output bit [3:0] y1, y2, y3, y4);
  function bit [3:0] inc(input bit [3:0] v); inc = v + 4'd1; endfunction
  function bit [3:0] sat(input bit [3:0] v);
    if (v > 4'd12) return 4'd12;
    return v;
  endfunction
  assign y1 = inc(a);
  always_ff @(posedge clk) y2 <= inc(b);
  always_comb begin
    y3 = 4'd0;
    for (int i = 0; i < 4; i++) begin
      if (a[i]) break;
      y3 = inc(y3);
    end
  end
  always_comb y4 = sat(a + b);
endmodule

module static_procs_tb;
  logic clk;
  bit [3:0] a, b, y1, y2, y3, y4;
  static_procs dut(.clk, .a, .b, .y1, .y2, .y3, .y4);
  initial begin
    clk = 0;
    a = 4'b0100;
    b = 4'b0011;
    #1 $display("y1=%b y3=%b y4=%b", y1, y3, y4);
    clk = 1;
    #1 $display("y2=%b", y2);
    clk = 0;
    a = 4'b1111;
    b = 4'b1111;
    #1 $display("y1=%b y3=%b y4=%b", y1, y3, y4);
    clk = 1;
    #1 $display("y2=%b", y2);
  end
endmodule

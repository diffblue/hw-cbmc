// An automatic variable with an initializer is re-initialized each time
// the block is entered, whereas a static variable is initialized once.
// Here, the automatic counter is 1 after every clock edge, while the
// static counter keeps counting.
module main(input clk);

  reg [3:0] a, s;

  always @(posedge clk) begin
    automatic reg [3:0] ac = 4'd0;
    static reg [3:0] st = 4'd0;
    ac = ac + 1;
    st = st + 1;
    a <= ac;
    s <= st;
  end

  p0: assert property (@(posedge clk) ##1 a == 1);
  p1: assert property (@(posedge clk) ##1 s == 1);

endmodule

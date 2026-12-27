module main(input clk, input d);

  // An unpacked struct nested in an unpacked struct, with 1-bit members.
  struct {
    struct {
      logic y;
      logic [1:0] z;
    } e;
    logic w;
  } n;

  initial begin
    n.e.y = 1;
    n.e.z = 2;
    n.w = 0;
  end

  // constants written into the 1-bit members
  always @(posedge clk) begin
    if(d)
      n.e.y <= 1;
    n.w <= 1;
  end

  p0: assert property (n.e.y == 1);
  p1: assert property (n.e.z == 2);
  p2: assert property (n.w == 0);

endmodule

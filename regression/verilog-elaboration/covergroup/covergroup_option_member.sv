module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg (int lim) with function sample(logic [3:0] v);
    cv : coverpoint v { bins lo = {[0:lim]}; }
  endgroup
  cg g;
  int x, y;
  initial begin
    g = new(3);
    g.cv.option.per_instance = 1;
  end
endmodule

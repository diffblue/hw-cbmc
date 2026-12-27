interface bus #(parameter int W = 8);
  logic [W-1:0] data;
endinterface
module m;
  virtual bus #(4) v;
  logic [7:0] x;
  bit [3:0] y;
  initial begin
    x = 8'hff;
    y = v.data;
    v.nosuch = 1;
  end
endmodule

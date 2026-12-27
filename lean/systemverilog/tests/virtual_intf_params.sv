// 25.9: virtual interface types with parameter values and a modport.
interface bus #(parameter int W = 8) (input logic clk);
  logic [W-1:0] data;
  logic valid;
  modport src (output data, output valid);
  modport dst (input data, input valid);
endinterface
class driver;
  virtual bus #(16) vif;
  virtual interface bus #(.W(16)).src vsrc;
  function void drive(logic [15:0] v);
    vif.data = v;
    vsrc.valid = 1'b1;
  endfunction
endclass
module m;
  logic clk;
  bus #(16) b16 (clk);
  bus b8 (clk);
  virtual bus #(.W(16)) v16;
  virtual bus v8;
  logic [15:0] x;
  logic [7:0] y;
  initial begin
    v16 = b16;
    v8 = b8;
    x = v16.data;
    y = v8.data;
  end
endmodule

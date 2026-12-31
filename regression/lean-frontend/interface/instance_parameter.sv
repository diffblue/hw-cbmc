// A parameter of an interface instance in a constant expression (25.10)
interface bus_if #(parameter int W = 4);
endinterface
module top;
  bus_if #(.W(16)) b16();
  localparam int L = b16.W;
endmodule

// A parameter of an interface through an interface port, also with a
// modport, in constant expressions (25.10): the value of the interface
// connected to the port (23.10)
interface bus_if #(parameter int W = 4);
  localparam int B = W / 2;
  logic [W-1:0] data;
  modport rd (input data);
endinterface
module sink #(parameter int EXP = 4) (bus_if p, bus_if.rd q);
  localparam int V = p.W;
  localparam int H = q.B;
  logic [V-1:0] x;
  if (V != EXP || H != EXP / 2) begin : bad
    $error("wrong parameter value through an interface port");
  end
  initial x = p.data;
endmodule
module top;
  bus_if #(8) b8();
  bus_if #(.W(16)) b16();
  bus_if b4();
  localparam int L = b16.W;
  sink #(8) s8(.p(b8), .q(b8));
  sink #(16) s16(.p(b16), .q(b16));
  sink s4(b4, b4);
endmodule

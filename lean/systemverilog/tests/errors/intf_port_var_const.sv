// a variable of an interface through an interface port is not a constant
// (11.2.1)
interface bus_if;
  logic [3:0] data;
endinterface
module user(bus_if p);
  localparam int V = p.data;
  logic [V-1:0] x;
endmodule

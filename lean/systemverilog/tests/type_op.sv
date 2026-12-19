// Type references and type comparisons (6.23)
module add_fixed #(type T = int) (input T a, b, output T s);
  assign s = a + b;
endmodule

module add_float #(type T = real) (input T a, b, output T s);
  assign s = a + b;
endmodule

module top #(parameter type T = type(logic [11:0]));
  bit [12:0] A_bus, B_bus, S_bus;
  parameter type bus_t = type(A_bus);
  localparam type U = type(bit [12:0]);
  localparam bit same = type(bus_t) == type(U);
  localparam bit diff = type(int) != type(bit signed [31:0]);
  real a = 4.76;
  real b = 0.74;
  var type(a + b) c;
  wire type(T) w;
  int i;
  generate
    case (type(bus_t))
      type(bit [12:0]): add_fixed #(bus_t) u (A_bus, B_bus, S_bus);
      type(real): add_float #(type(A_bus)) u (A_bus, B_bus, S_bus);
    endcase
    if (type(T) === type(logic [11:0])) begin : g
      logic x;
    end
  endgenerate
  initial begin
    case (type(T))
      type(logic [11:0]) : ;
      default            : $stop;
    endcase
    if (type(T) == type(logic [12:0])) $stop;
    if (type(T) != type(logic [11:0])) $stop;
    if (type(T) === type(logic [12:0])) $stop;
    if (type(T) !== type(logic [11:0])) $stop;
    if (type(byte) != type(bit signed [7:0])) $stop;
    if (type(i + 3) != type(int)) $stop;
    c = type(c)'(i);
    A_bus = type(A_bus)'(i + 3);
  end
endmodule

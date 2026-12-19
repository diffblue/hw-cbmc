// Type comparisons are constants (6.23)
module top #(parameter type T = type(logic [11:0]));
  bit [12:0] A_bus;
  parameter type bus_t = type(A_bus);
  localparam bit same = type(bus_t) == type(bit [12:0]);
  int i = 5;
  generate
    case (type(bus_t))
      type(bit [12:0]): begin : g initial $display("fixed"); end
      type(real): begin : g initial $display("float"); end
    endcase
  endgenerate
  initial begin
    $display("same=%0d", same);
    case (type(T))
      type(logic [12:0]) : $display("13 bits");
      type(logic [11:0]) : $display("12 bits");
      default            : $display("other");
    endcase
    $display("%0d %0d %0d %0d", type(T) == type(logic [11:0]), type(T) != type(logic [11:0]),
             type(T) === type(int), type(byte) !== type(bit signed [7:0]));
    A_bus = type(A_bus)'(i + 3);
    $display("%0d %0d", A_bus, $bits(type(i + 3)'(i)));
  end
endmodule

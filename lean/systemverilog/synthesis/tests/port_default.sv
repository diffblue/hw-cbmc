// The default values of omitted input ports (23.2.2.4), evaluated in the
// scope of the instantiated module: not named, after the last ordered
// connection, or not declared in the parent with .* (23.3.2.4); `.a()` and
// a blank ordered connection leave the port unconnected.
module sub #(parameter P = 3) (input logic [7:0] a = 8'd5, input logic [7:0] b = P + 1,
                               output logic [7:0] y);
  assign y = a + b;
endmodule
module port_default(input logic [7:0] b, output logic [7:0] y1, y2, y3, y4, y5);
  sub u1(.y(y1));                  // a = 5, b = 4
  sub #(10) u2(.*, .y(y2));        // a = 5, b = b
  sub u3(8'd1, , y3);              // a = 1, b unconnected
  sub u4(.a(), .b(8'd2), .y(y4));  // a unconnected, b = 2
  sub #(20) u5(8'd7);              // a = 7, b = 21
  assign y5 = u5.y;
endmodule

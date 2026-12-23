// Streaming concatenations (11.4.14): right-to-left streaming reverses the
// order of the slices (11.4.14.2), the last slice may be shorter; a value
// narrower than its target is left-aligned (zeros on the right).
module stream(input logic [7:0] x, input logic [2:0] y,
              output logic [7:0] o1, o2, o3, o4, output logic [10:0] o5,
              output logic [15:0] o6, output logic [10:0] o7);
  assign o1 = {<<{x}};
  assign o2 = {<<3{x}};
  assign o3 = {<<4{x}};
  assign o4 = {>>{x}};
  assign o5 = {<<2{x, y}};
  assign o6 = {<<{x}};
  assign o7 = {>>3{y, x}};
endmodule

`define W 4
`define V 'hf
`define D 3
module m;
  logic [3:0] a, b, c;
  initial begin
    a = `W'b1010;
    b = `W `V;
    c = 4'd`D;
  end
endmodule

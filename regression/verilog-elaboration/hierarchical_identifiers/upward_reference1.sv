module leaf;
  wire [7:0] w = 8'd3;

  function [7:0] f(input [7:0] y);
    return y;
  endfunction
endmodule

module sub(input [7:0] a);
  if(1) begin : g
    // 1800-2017 23.8: upward name references, using the name of an
    // enclosing module
    initial p1: assert (main.data == 8'd5 && a == 8'd5);
    initial p2: assert (main.outer[1].x == 8'd1);
    initial p3: assert (middle.v == 8'd6);
    initial p4: assert (main.first.w == 8'd3);
    initial p5: assert (main.first.f(8'd4) == 8'd4);
  end
endmodule

module middle(input [7:0] a);
  wire [7:0] v = 8'd6;
  sub s(a);
endmodule

module main;

  wire [7:0] data = 8'd5;

  generate
    for(genvar i = 0; i < 2; i = i + 1) begin : outer
      wire [7:0] x = i;
    end
  endgenerate

  leaf first();
  middle m(data);

endmodule

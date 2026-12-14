module main;

  // initial values for elements with negative indices
  reg [7:0] t [-2:1];  // ascending
  reg [7:0] u [1:-2];  // descending

  initial begin
    t[-2] = 1;
    t[-1] = 2;
    t[0] = 3;
    t[1] = 4;
    u[-2] = 1;
    u[-1] = 2;
    u[0] = 3;
    u[1] = 4;
  end

  p0: assert final (t[-2] == 1 && t[-1] == 2 && t[0] == 3 && t[1] == 4);
  p1: assert final (u[-2] == 1 && u[-1] == 2 && u[0] == 3 && u[1] == 4);

  // there is an initial state
  p2: assert final (t[0] != 3);

endmodule

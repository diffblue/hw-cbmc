// 1800-2017 A.6.3: an action_block does not have a null statement before
// "else". The assertions below hence end with the semicolon, and the "else"
// belongs to the "if".
module main(input a);

  parameter P = 0;

  reg [7:0] x, y;

  always_comb begin
    x = 0;
    y = 0;

    if(a)
      assert(1);
    else
      x = 1;

    if(!a)
      assume(1);
    else
      y = 1;

    p0: assert(x == !a);
    p1: assert(y == a);
  end

  // if-generate
  if(P)
    p2: assert final (1);
  else
    p3: assert final (1);

  if(P)
    p4: assert property (@(posedge x[0]) 1);
  else
    p5: assert property (@(posedge x[0]) 1);

endmodule

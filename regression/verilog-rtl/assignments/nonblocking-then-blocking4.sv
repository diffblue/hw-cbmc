module main(input clk, input c, d, input [3:0] a, b, input [1:0] s);

  // The updates of nonblocking assignments are done after all blocking
  // assignments of the time step, in the order in which the assignments are
  // executed (1800-2017 4.9.3, 10.4.2).
  reg [3:0] nested, last, read, seen, loop, sel;

  always_ff @(posedge clk) begin
    if(c) begin
      if(d)
        nested <= a;
      nested = 1;
    end
    else
      nested[0] <= a[0];
    nested = nested + b;
  end

  // the last nonblocking assignment that is executed wins, per bit
  always @(posedge clk) begin
    last <= a;
    last = 0;
    if(c)
      last[2:1] <= b[2:1];
    last[3:2] = 0;
    if(d)
      last[1:0] <= 3;
  end

  // reads only see the values assigned by the blocking assignments
  always @(posedge clk) begin
    read = b;
    if(c)
      read <= a;
    seen = read;
    read++;
  end

  always @(posedge clk) begin
    for(int k = 0; k < 4; k++) begin
      if(a[k])
        loop[k] <= b[k];
      loop[k] = c;
      if(k == 1 && d)
        break;
    end
    loop[3] = 0;
  end

  always @(posedge clk) begin
    case(s)
      0: sel <= a;
      1: sel[1:0] <= a[1:0];
      2: sel = a;
    endcase
    sel[2:0] = b[2:0];
  end

  p0: assert property (@(posedge clk) 1 |=>
    nested == $past(c ? (d ? a : 4'(b + 1)) :
      {3'((nested + b) >> 1), a[0]}));
  p1: assert property (@(posedge clk) 1 |=>
    last == $past({a[3], c ? b[2] : a[2],
      d ? 2'b11 : {c ? b[1] : a[1], a[0]}}));
  p2: assert property (@(posedge clk) 1 |=>
    read == $past(c ? a : 4'(b + 1)) && seen == $past(b));
  p3: assert property (@(posedge clk) 1 |=>
    loop[0] == $past(a[0] ? b[0] : c) &&
    loop[1] == $past(a[1] ? b[1] : c) &&
    loop[2] == $past(d ? loop[2] : a[2] ? b[2] : c) &&
    loop[3] == $past(!d && a[3] && b[3]));
  p4: assert property (@(posedge clk) 1 |=>
    sel == $past(s == 0 ? a :
                 s == 1 ? {sel[3], b[2], a[1:0]} :
                 s == 2 ? {a[3], b[2:0]} : {sel[3], b[2:0]}));

  // must be refuted
  p5: assert property (@(posedge clk) 1 |=> nested == $past(4'(b + 1)));
  p6: assert property (@(posedge clk) 1 |=> last == $past(a));
  p7: assert property (@(posedge clk) 1 |=> seen == $past(c ? a : b));
  p8: assert property (@(posedge clk) 1 |=> loop[3] == 0);
  p9: assert property (@(posedge clk) 1 |=> sel[2:0] == $past(b[2:0]));

endmodule

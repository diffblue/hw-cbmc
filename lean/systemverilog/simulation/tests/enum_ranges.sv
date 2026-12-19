// enum name ranges (6.19.2) and specparams (6.20.5)
module top;
  enum {start = 10, stop[11:13], go[2] = 20, back[3:1]} e;
  specparam tdelay = 5;
  initial begin
    e = stop12;
    $display("%0d %s", e, e.name());
    e = back1;
    $display("%0d %s", e, e.name());
    e = go1;
    $display("%0d %s %0d", e, e.name(), e.num());
    #tdelay $display("%0t", $time);
  end
endmodule

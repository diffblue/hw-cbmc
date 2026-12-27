// 1800-2017 A.6.8: a for_variable_declaration may declare several
// variables of the same type
module main;

  initial begin
    int k, w;
    k = 0;
    for(byte x = 0, y = 5; x < 4; x++, y--)
    begin
      k += x * y;
      w = $bits(y);
    end
    assert(k == 0*5 + 1*4 + 2*3 + 3*2);
    assert(w == 8);
  end

endmodule

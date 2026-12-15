// 1800-2017 A.6.8: the step of a for loop is a list of assignments
module main;

  initial begin
    int i, j, k;
    j = 0;
    for(i = 0; i < 3; i++, j += 2)
      k = i;
    assert(i == 3);
    assert(j == 6);
    assert(k == 2);
  end

endmodule

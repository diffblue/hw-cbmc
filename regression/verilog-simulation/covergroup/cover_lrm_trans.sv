// Covergroups: the examples of transition bins of 19.5.2.
module top;
  bit [4:1] v_a;
  logic [3:0] v;

  // 19.5.2: sa has the sequences 4=>5=>6, 7=>11, 8=>11, 9=>11, 10=>11,
  // 7=>12, 8=>12, 9=>12, 10=>12; sb[] has a bin for each of them; sc is
  // the unbounded sequence 12=>...=>3; allother is incremented when no
  // other transition bin increments and no pending transition remains
  // pending.
  covergroup cg with function sample();
    coverpoint v_a
    {
      bins sa = (4 => 5 => 6), ([7:9],10=>11,12);
      bins sb[] = (4=> 5 => 6), ([7:9],10=>11,12);
      bins sc = (12 => 3 [-> 1]);
      bins allother = default sequence ;
    }
  endgroup

  // 19.5.2: overlapping matches; a bin is incremented at most once per
  // sample.
  covergroup sg with function sample();
    coverpoint v
    {
      bins b2 = ( 2 [-> 3:5] );               // 3 to 5 nonconsecutive 2's
      bins b3 = ( 3 [-> 3:5] );               // 3 to 5 nonconsecutive 3's
      bins b5 = ( 5 [* 3] );                  // 3 consecutive 5's
      bins b6 = ( 1 => 3 [-> 4:6] => 1);      // 1, 4 to 6 goto 3's, then a 1
      bins b7 = ( 1 => 2 [= 3:6] => 5);       // 1, 3 to 6 2's, later a 5
    }
  endgroup

  cg c = new;
  sg s = new;
  int cov, tot;
  real r;

  initial begin
    // "4 5 7 11 8 12 2 2 3": allother increments twice, on the 7 (5=>7
    // fails the pending 4=>5=>6) and on the 8 (11=>8); not on 12=>2=>2,
    // where sc remains pending.  sa: 7=>11, 8=>12; sc: 12=>2=>2=>3.
    begin
      automatic bit [4:1] xs[$] = '{4, 5, 7, 11, 8, 12, 2, 2, 3};
      foreach (xs[i]) begin v_a = xs[i]; c.sample(); end
    end
    // the sequence of 19.5.2: b3 is first incremented on the 6th sample,
    // b2 on the 8th, b6 on the 12th, b7 on the 13th, b5 on the 15th;
    // in all: b2 on the 8th and 10th, b3 on the 6th, 9th and 11th, b5 on
    // the 15th to 18th sample.
    begin
      automatic logic [3:0] ys[$] = '{1, 4, 3, 2, 3, 3, 2, 2, 3, 2, 3, 1, 5, 5, 5, 5, 5, 5};
      foreach (ys[i]) begin
        v = ys[i]; s.sample();
        r = s.get_inst_coverage(cov, tot);
        $display("sample %0d: %0d of %0d bins", i + 1, cov, tot);
      end
    end
  end
endmodule

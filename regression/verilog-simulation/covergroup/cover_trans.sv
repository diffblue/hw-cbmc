// Covergroups (19.5.2): transition bins.
module top;
  logic [3:0] v;

  covergroup cg with function sample();
    cv : coverpoint v {
      bins t12 = (1 => 2);              // 1 followed by 2
      bins t123 = (1 => 2 => 3);        // three samples
      bins sets = (4, 5 => 6, 7);       // one bin: 4=>6, 4=>7, 5=>6, 5=>7
      bins each[] = (4, 5 => 6, 7);     // a bin for each of the 4 transitions
      bins rep = (8 [* 3]);             // 8 => 8 => 8
      bins rng = (9 [* 2:3] => 10);     // 9=>9=>10 or 9=>9=>9=>10
      bins go = (1 => 3 [-> 2] => 4);   // 1, then 3 twice (with other values
                                        // between), then 4 right after
      bins non = (1 => 3 [= 2] => 5);   // as [->], but other values may also
                                        // follow the second 3 before the 5
      bins two = (11 => 12), (12 => 11);
    }
  endgroup

  cg g = new;
  int cov, tot;
  real r;

  task automatic run(input logic [3:0] vals[$]);
    foreach (vals[i]) begin v = vals[i]; g.sample(); end
  endtask

  task show(string what);
    r = g.get_inst_coverage(cov, tot);
    $display("%s: %0.2f%% (%0d/%0d)", what, r, cov, tot);
  endtask

  initial begin
    // 12 bins: t12, t123, sets, each[4=>6], each[4=>7], each[5=>6],
    // each[5=>7], rep, rng, go, non, two
    show("start");                  // 0/12
    run('{1, 2});                   // t12
    show("1 2");                    // 1/12 = 8.33
    run('{3});                      // t123 (1 2 3)
    show("3");                      // 2/12 = 16.67
    run('{4, 6, 5, 7});             // sets (4=>6, 5=>7), each[4=>6], each[5=>7];
    show("4 6 5 7");                // 6=>5 is no transition of a bin: 5/12 = 41.67
    run('{8, 8});                   // rep needs three 8s
    show("8 8");                    // 5/12
    run('{8});                      // rep
    show("8");                      // 6/12 = 50.00
    run('{9, 10});                  // one 9 only: rng is not hit
    show("9 10");                   // 6/12
    run('{9, 9, 9, 10});            // rng (9=>9=>9=>10, and 9=>9=>10)
    show("9 9 9 10");               // 7/12 = 58.33
    run('{1, 3, 0, 3, 0, 4});       // go: the 4 does not follow the second 3
    show("1 3 0 3 0 4");            // 7/12
    run('{1, 3, 0, 3, 4});          // go
    show("1 3 0 3 4");              // 8/12 = 66.67
    run('{1, 0, 3, 3, 0, 0, 5});    // non
    show("1 0 3 3 0 0 5");          // 9/12 = 75.00
    run('{12, 11});                 // two (12 => 11)
    show("12 11");                  // 10/12 = 83.33
  end
endmodule

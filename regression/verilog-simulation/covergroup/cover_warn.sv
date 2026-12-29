// Covergroups (19.5.7, 19.5.4, 19.5.1): the warnings for values of bins
// that are not values of the type of the coverpoint (cover_warn.stderr),
// and the bins that are left.
module top;
  bit [1:0] a;
  logic signed [2:0] s;
  covergroup cg with function sample();
    ca : coverpoint a {
      // 19.5.7: x and z of a wildcard value are all possible 0 and 1
      // values before the rules are applied: 4'b1?0? has no value of the
      // type bit [1:0]; of 3'b?01, the value 1 is one, 5 is not
      wildcard bins w1 = { 4'b1?0? };
      wildcard bins w2 = { 3'b?01 };
      // real bounds: the integers of the range, 1 and 2
      bins r = { [0.5:2.5] };
      // a bound with x in bins that are not wildcard bins: no range
      bins x = { [2'b1x:3], 0 };
      // in wildcard bins, a bound stands for its lowest or highest
      // value: [2'b10:3]
      wildcard bins wr = { [2'b1?:3] };
      // an empty range
      bins e = { [3:2] };
    }
    cs : coverpoint s {
      // a negative value of a signed coverpoint; 3'sb1?? as a wildcard
      // has -4 ... -1; 4 is not a value of the type
      bins m = { -4 };
      wildcard bins neg = { 3'sb1?? };
      bins big = { 4 };
    }
  endgroup
  cg g = new;
  initial begin
    a = 1; s = -2; g.sample();
    a = 2; s = 3; g.sample();
    a = 0; g.sample();
  end
endmodule

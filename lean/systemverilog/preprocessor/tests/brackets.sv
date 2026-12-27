// Brackets in actual arguments and defaults (22.5.1): commas and right
// parentheses inside matched (), [], {} do not separate or end an
// argument.  A closing bracket closes the innermost open bracket of its
// kind (open brackets of other kinds inside it are unmatched); one
// without an open bracket of its kind is plain text, except that a `)`
// then ends the argument list.
`define M(x, y=Y) <x|y>
`define N(x=a], y=}) <x|y>
`define O(x=(a, b], y={c, d)) <x|y>
module brackets;
  `M(a])
  `M(a}, b)
  `M((a]), b)
  `M([a), b])
  `M({a, b)})
  `M(a[1], {b, c})
  `M(], })
  `M(a), b)
  `M(y {) z
  `M([a{b], c)
  `M({a, (b}, c), d)
  `N()
  `O()
endmodule

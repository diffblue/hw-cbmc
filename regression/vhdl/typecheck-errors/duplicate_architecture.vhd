-- IEEE 1076-2008 3.3.1: "an architecture body shall have a simple name
-- that is distinct from the simple names of all other architecture
-- bodies associated with the same entity declaration" (likewise
-- 1076-1993 1.2).
entity duplicate_architecture is
end;
architecture rtl of duplicate_architecture is
begin
end;
architecture rtl of duplicate_architecture is -- illegal: already declared
begin
end;

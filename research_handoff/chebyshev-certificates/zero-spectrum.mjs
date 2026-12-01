import { readFileSync, writeFileSync } from 'node:fs';

const [input, output, rawCount = '2048', rawStep = String(2 ** -20), ...extra] = process.argv.slice(2);
const count = Number(rawCount);
const step = Number(rawStep);
if (!input || !output || extra.length || !Number.isSafeInteger(count) || count < 1 ||
    !Number.isFinite(step) || step <= 0) {
  console.error('Usage: node zero-spectrum.mjs ORDINATES TERMS [COUNT] [STEP]');
  process.exit(2);
}

const ordinates = readFileSync(input, 'utf8').trim().split(/\s+/);
if (count > ordinates.length) throw new Error('The input has fewer ordinates than requested');
const terms = [];
let previous = 0;
for (let i = 0; i < count; i++) {
  const ordinate = Number(ordinates[i]);
  const frequency = step * ordinate;
  if (!(ordinate > previous && frequency < 2 * Math.PI)) {
    throw new Error(`Invalid ordinate or frequency at row ${i + 1}`);
  }
  previous = ordinate;
  const denominator = 0.25 + ordinate ** 2;
  terms.push(`${frequency} ${0.5 / denominator} ${-ordinate / denominator}`);
}
writeFileSync(output, terms.join('\n') + '\n');
console.log(`Prepared ${terms.length} sample terms with step ${step}`);
